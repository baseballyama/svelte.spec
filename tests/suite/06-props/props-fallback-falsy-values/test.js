import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.fallback.undefined', 'props.server.fallback'],
	description: 'Boundary values: false, NaN, -0 and 0n are used as they are; void 0, a spread property whose value is undefined and a spread without the property use the fallback',
	kind: 'runtime',
	html: '<p>boolean:false</p><p>number:NaN</p><p>number:0</p><p>bigint:0</p><p>string:fallback</p><p>string:fallback</p><p>string:fallback</p>'
});
