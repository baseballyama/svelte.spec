<svelte:options runes={true} />

<script>
	import { mount, unmount } from 'svelte';
	import { bound, log, write } from './page.svelte.js';
	import Root from './Root.svelte';

	const host = document.createElement('div');
	let app;
	let promise = null;

	/** The elements in document order: number, text and content. */
	const show = (node) =>
		Array.from(node.children, (n) => `${n.id}=${Array.from(n.childNodes, (t) => (t.nodeType === 3 ? t.data.trim() : '')).join('')}(${show(n)})`).join('');

	export const start = () => void (app = mount(Root, { target: host, intro: false }));
	export const set = write;
	export function end(probe) {
		promise = 'pending';
		// the second callback is registered last, so it is called first exactly if the promise is still pending
		unmount(app, { outro: true }).then(() => (promise = `resolved, ${host.childNodes.length} nodes`));
		if (probe) Promise.resolve().then(() => log.push(`promise ${promise}`));
	}
	export const dom = () => show(host);
	/** By element and instance: in which order different ones do something is not compared here. */
	export const logged = () => log.splice(0).sort((a, b) => (a.split(' ')[0] < b.split(' ')[0] ? -1 : a.split(' ')[0] > b.split(' ')[0] ? 1 : 0));
	export const bindings = () => Object.entries(bound).map(([n, app]) => `${n}:${app?.instance ?? null}`).join(' ');
	export const settled = () => promise;
</script>
