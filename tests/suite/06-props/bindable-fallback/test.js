import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.fallback.unbound'],
	description: 'The argument of $bindable() is the fallback when the prop is absent or undefined and not bound',
	kind: 'runtime',
	html: '<p>fallback</p><p>fallback</p><p>bound</p>'
});
