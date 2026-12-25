import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydratable.csp.none'],
	description: "Without a nonce and a hash, the script element has no nonce attribute and hashes.script is empty",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ csp: {} }, [
			['await', {"head":"<meta name=\"m\">","body":"<p>&lt;/script>&lt;!--</p><p>second</p>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]],
		[{ csp: { hash: false } }, [
			['await', {"head":"<meta name=\"m\">","body":"<p>&lt;/script>&lt;!--</p><p>second</p>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]],
		[{ csp: { nonce: undefined, hash: undefined } }, [
			['await', {"head":"<meta name=\"m\">","body":"<p>&lt;/script>&lt;!--</p><p>second</p>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]],
		[undefined, [
			['await', {"head":"<meta name=\"m\">","body":"<p>&lt;/script>&lt;!--</p><p>second</p>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]],
		[{}, [
			['await', {"head":"<meta name=\"m\">","body":"<p>&lt;/script>&lt;!--</p><p>second</p>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]]
	])
});
