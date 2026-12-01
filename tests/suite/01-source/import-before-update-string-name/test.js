import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.import.before-after-update", "lifecycle.legacy-only"],
	description: "beforeUpdate imported with a string-literal name in runes mode is accepted by the compiler; calling it throws lifecycle_legacy_only on the client and does nothing on the server",
	kind: "runtime",
	runtimeError: { client: 'lifecycle_legacy_only', hydrate: 'lifecycle_legacy_only' },
	ssrHtml: '<p>0</p>'
});
