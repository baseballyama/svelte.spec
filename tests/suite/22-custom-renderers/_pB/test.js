import { defineTest } from '#harness';
export default defineTest({
	spec: ['renderer.probe'],
	kind: 'runtime',
	modes: ['client'],
	compileOptions: {"experimental":{"customRenderer":true},"preserveComments":true},
	async test({ module: m, assert, flushSync, target }) {
		const { svelte, renderer, serialize, createTestRenderer } = m;
		const log = (...a) => console.error(...a);
		const tryit = (label, fn) => { try { const r = fn(); log(label, 'ok', r); } catch (e) { log(label, 'ERR', e.message.split('\n')[0]); } };
		// mount with renderer
		const root = renderer.createFragment();
		const pre = renderer.createElement('pre'); renderer.insert(root, pre, null);
		const app = svelte.mount(m.Scene, { target: root, renderer, props: { msg: 'm' }, anchor: pre });
		flushSync(); log('mount', serialize(root), root.children.map(c => c.type));
		await svelte.unmount(app); log('after unmount', serialize(root), root.children.map(c => c.type));
		// legacy
		const r2 = renderer.createFragment();
		const lg = svelte.mount(m.Legacy, { target: r2, renderer, props: { a: 2 } }); flushSync(); log('legacy', serialize(r2));
		// DOM inside custom (host)
		const r3 = renderer.createFragment();
		const w = svelte.mount(m.Wrap, { target: r3, renderer }); flushSync(); log('wrap', serialize(r3));
		const st = m.renderer;
		// DOM comp mounted with renderer
		const r4 = renderer.createFragment();
		const d = svelte.mount(m.Dom, { target: r4, renderer }); flushSync(); log('dom with renderer', serialize(r4));
		// raw
		tryit('rawfailed', () => { const r = renderer.createFragment(); svelte.mount(m.RawFailed, { target: r, renderer }); flushSync(); return serialize(r); });
		tryit('rawrender', () => { const r = renderer.createFragment(); svelte.mount(m.RawRender, { target: r, renderer }); flushSync(); return serialize(r); });
		// no embed/host
		const { renderer: plain } = createTestRenderer({ embed: false, host: false });
		tryit('plain dom in plain', () => { const r = plain.createFragment(); svelte.mount(m.Dom, { target: r, renderer: plain }); });
		tryit('scene in dom target', () => { const t = document.createElement('div'); svelte.mount(m.Scene, { target: t }); flushSync(); return t.outerHTML + serialize(t); });
		throw new Error('show');
	}
});
