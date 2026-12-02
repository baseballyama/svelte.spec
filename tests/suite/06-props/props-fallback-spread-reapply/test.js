import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.fallback.undefined', 'props.fallback.reapply', 'props.read.reactive'],
	description: 'With a spread attribute, the fallback is kept while the spread value of the prop is undefined, also when other spread properties change, and applies again when it becomes undefined (ported from runtime-runes/props-spread-fallback)',
	kind: 'runtime',
	html: '<button>a</button><button>b</button><p>true fallback</p>',

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('button');
		const p = () => target.querySelector('p').innerHTML;
		a.click();
		flushSync();
		assert.equal(p(), 'false fallback');
		b.click();
		flushSync();
		assert.equal(p(), 'false defined');
		a.click();
		flushSync();
		assert.equal(p(), 'true defined');
		b.click();
		flushSync();
		assert.equal(p(), 'true fallback');
	}
});
