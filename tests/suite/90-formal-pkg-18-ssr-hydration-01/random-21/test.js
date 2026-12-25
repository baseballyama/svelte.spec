import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.html-alias', 'api.render.html-deprecated', 'api.render.props', 'api.render.result', 'api.render.sync-mode-await', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component without asynchronous work gives what the model says (seed 21, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { p: true, q: '<&', x: 3 }, csp: { nonce: 'n0' } }, [
			['head', "<meta name=\"&lt;&amp;\"><meta name=\"false\">"],
			['html', "<p>3-false</p><b>false/3</b>"],
			['body', "<p>3-false</p><b>false/3</b>"],
			['await', {"head":"<meta name=\"&lt;&amp;\"><meta name=\"false\">","body":"<p>3-false</p><b>false/3</b>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { q: '' }, idPrefix: '', csp: { nonce: 'n0' } }, [
			['body', "<p>-false</p><b>false/</b>"],
			['html', "<p>-false</p><b>false/</b>"],
			['head', "<meta name=\"\"><meta name=\"false\">"],
			['await', {"head":"<meta name=\"\"><meta name=\"false\">","body":"<p>-false</p><b>false/</b>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: '<&', x: '' }, idPrefix: '' }, [
			['body', "<p>-false</p><b>false/</b>"],
			['head', "<meta><meta name=\"false\">"],
			['html', "<p>-false</p><b>false/</b>"],
			['await', {"head":"<meta><meta name=\"false\">","body":"<p>-false</p><b>false/</b>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: '<&', q: undefined, x: 's' }, csp: { nonce: '', hash: true } }, [
			['body', "<p>s-false</p><b>false/s</b>"],
			['body', "<p>s-false</p><b>false/s</b>"],
			['head', "<meta><meta name=\"false\">"],
			['await', {"head":"<meta><meta name=\"false\">","body":"<p>s-false</p><b>false/s</b>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { q: '', x: true } }, [
			['html', "<p>true-false</p><b>false/true</b>"],
			['body', "<p>true-false</p><b>false/true</b>"],
			['head', "<meta name=\"\"><meta name=\"false\">"],
			['await', {"head":"<meta name=\"\"><meta name=\"false\">","body":"<p>true-false</p><b>false/true</b>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: undefined, q: 's', x: 3 }, idPrefix: 'a' }, [
			['body', "<p>3-false</p><b>false/3</b>"],
			['head', "<meta name=\"s\"><meta name=\"false\">"],
			['html', "<p>3-false</p><b>false/3</b>"],
			['await', {"head":"<meta name=\"s\"><meta name=\"false\">","body":"<p>3-false</p><b>false/3</b>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]]
	])
});
