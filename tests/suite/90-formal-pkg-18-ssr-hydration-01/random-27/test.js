import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.csp-invalid', 'api.render.html-alias', 'api.render.props', 'api.render.props-default', 'api.render.result', 'api.render.sync-mode-await', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component without asynchronous work gives what the model says (seed 27, without async mode)",
	kind: 'runtime',
	modes: ['server'],
	testServer: (ctx) => runSessions(ctx, [
		[{}, [
			['await', {"head":"<meta><meta name=\"s\">","body":"<b>-s</b><em>2</em><div><b>-</b><b>-</b><b>s/</b></div>","html":"<b>-s</b><em>2</em><div><b>-</b><b>-</b><b>s/</b></div>","script":null,"hashes":[]}],
			['body', "<b>-s</b><em>2</em><div><b>-</b><b>-</b><b>s/</b></div>"],
			['body', "<b>-s</b><em>2</em><div><b>-</b><b>-</b><b>s/</b></div>"],
			['body', "<b>-s</b><em>2</em><div><b>-</b><b>-</b><b>s/</b></div>"]
		]],
		[{ props: { q: '<&', x: null }, idPrefix: 'a', csp: { nonce: '', hash: true } }, [
			['html', "<b>-s</b><em>2</em><div><b>&lt;&amp;-</b><b>&lt;&amp;-</b><b>s/&lt;&amp;</b></div>"],
			['body', "<b>-s</b><em>2</em><div><b>&lt;&amp;-</b><b>&lt;&amp;-</b><b>s/&lt;&amp;</b></div>"],
			['head', "<meta name=\"&lt;&amp;\"><meta name=\"s\">"],
			['await', {"head":"<meta name=\"&lt;&amp;\"><meta name=\"s\">","body":"<b>-s</b><em>2</em><div><b>&lt;&amp;-</b><b>&lt;&amp;-</b><b>s/&lt;&amp;</b></div>","html":"<b>-s</b><em>2</em><div><b>&lt;&amp;-</b><b>&lt;&amp;-</b><b>s/&lt;&amp;</b></div>","script":null,"hashes":[]}]
		]],
		[{ idPrefix: 'a', csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}],
		[{ props: { q: 0 }, csp: {} }, [
			['body', "<b>-s</b><em>2</em><div><b>0-</b><b>0-</b><b>s/0</b></div>"],
			['body', "<b>-s</b><em>2</em><div><b>0-</b><b>0-</b><b>s/0</b></div>"],
			['html', "<b>-s</b><em>2</em><div><b>0-</b><b>0-</b><b>s/0</b></div>"],
			['await', {"head":"<meta name=\"0\"><meta name=\"s\">","body":"<b>-s</b><em>2</em><div><b>0-</b><b>0-</b><b>s/0</b></div>","html":"<b>-s</b><em>2</em><div><b>0-</b><b>0-</b><b>s/0</b></div>","script":null,"hashes":[]}]
		]],
		[{ csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}],
		[undefined, [
			['await', {"head":"<meta><meta name=\"s\">","body":"<b>-s</b><em>2</em><div><b>-</b><b>-</b><b>s/</b></div>","html":"<b>-s</b><em>2</em><div><b>-</b><b>-</b><b>s/</b></div>","script":null,"hashes":[]}],
			['html', "<b>-s</b><em>2</em><div><b>-</b><b>-</b><b>s/</b></div>"],
			['body', "<b>-s</b><em>2</em><div><b>-</b><b>-</b><b>s/</b></div>"],
			['html', "<b>-s</b><em>2</em><div><b>-</b><b>-</b><b>s/</b></div>"]
		]]
	])
});
