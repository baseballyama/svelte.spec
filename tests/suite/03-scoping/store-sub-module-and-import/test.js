import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.declared-store"],
	description: "Stores declared in the module script and imported stores can be subscribed in the instance script and the template",
	kind: 'runtime',
	html: "<p>module imported module/imported</p>"
});
