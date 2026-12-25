import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydratable.csp.hash'],
	description: "With a truthy hash, hashes.script has the SHA-256 hash of the text of the script element of hydratable values",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ csp: { hash: true } }, [
			['await', {"head":"<meta name=\"m\">","body":"<p>&lt;/script>&lt;!--</p><p>second</p>","html":{"error":"html_deprecated"},"script":{},"hashes":["hash of the script"]}]
		]],
		[{ csp: { hash: 1 } }, [
			['await', {"head":"<meta name=\"m\">","body":"<p>&lt;/script>&lt;!--</p><p>second</p>","html":{"error":"html_deprecated"},"script":{},"hashes":["hash of the script"]}]
		]],
		[{ csp: { nonce: undefined, hash: 'yes' } }, [
			['await', {"head":"<meta name=\"m\">","body":"<p>&lt;/script>&lt;!--</p><p>second</p>","html":{"error":"html_deprecated"},"script":{},"hashes":["hash of the script"]}]
		]]
	])
});
