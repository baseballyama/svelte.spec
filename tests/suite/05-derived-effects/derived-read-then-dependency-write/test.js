import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.lazy.recompute","derived.server"],
	description: "A derived read during initialization reflects a later write to its dependency when it is read again, on the client and on the server",
	kind: 'runtime',
	html: '<p>3 24</p>'
});
