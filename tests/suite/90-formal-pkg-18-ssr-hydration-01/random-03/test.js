import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.csp-invalid', 'api.render.html-alias', 'api.render.props', 'api.render.props-default', 'api.render.result', 'api.render.sync-mode-await', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component without asynchronous work gives what the model says (seed 3, without async mode)",
	kind: 'runtime',
	modes: ['server'],
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { q: 3 }, csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}],
		[{ props: { q: 3 } }, [
			['await', {"head":"<meta name=\"3\"><meta name=\"3\">","body":"<b>false-false</b><b>3/</b><b>3-3</b>","html":"<b>false-false</b><b>3/</b><b>3-3</b>","script":null,"hashes":[]}],
			['body', "<b>false-false</b><b>3/</b><b>3-3</b>"],
			['body', "<b>false-false</b><b>3/</b><b>3-3</b>"],
			['head', "<meta name=\"3\"><meta name=\"3\">"]
		]],
		[undefined, [
			['await', {"head":"<meta name=\"3\"><meta name=\"3\">","body":"<b>false-false</b><b>3/</b><b>3-3</b>","html":"<b>false-false</b><b>3/</b><b>3-3</b>","script":null,"hashes":[]}],
			['head', "<meta name=\"3\"><meta name=\"3\">"],
			['body', "<b>false-false</b><b>3/</b><b>3-3</b>"],
			['head', "<meta name=\"3\"><meta name=\"3\">"]
		]],
		[{}, [
			['head', "<meta name=\"3\"><meta name=\"3\">"],
			['html', "<b>false-false</b><b>3/</b><b>3-3</b>"],
			['html', "<b>false-false</b><b>3/</b><b>3-3</b>"],
			['await', {"head":"<meta name=\"3\"><meta name=\"3\">","body":"<b>false-false</b><b>3/</b><b>3-3</b>","html":"<b>false-false</b><b>3/</b><b>3-3</b>","script":null,"hashes":[]}]
		]],
		[{ props: { q: null }, csp: { nonce: 'n0' } }, [
			['await', {"head":"<meta name=\"3\"><meta name=\"3\">","body":"<b>false-false</b><b>3/</b><b>3-3</b>","html":"<b>false-false</b><b>3/</b><b>3-3</b>","script":null,"hashes":[]}],
			['body', "<b>false-false</b><b>3/</b><b>3-3</b>"],
			['body', "<b>false-false</b><b>3/</b><b>3-3</b>"],
			['body', "<b>false-false</b><b>3/</b><b>3-3</b>"]
		]],
		[{ csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}]
	])
});
