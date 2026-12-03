import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.fallback.undefined', 'props.server.fallback'],
	description: 'A fallback expression may read props declared earlier in the same pattern and other variables (initial values only: all these fallbacks are simple, so their later re-evaluation is implementation-defined; ported from runtime-runes/assign-prop-to-prop)',
	kind: 'runtime',
	html: '<p>5</p><p>5</p><p>25</p><p>65</p>'
});
