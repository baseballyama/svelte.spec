import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.csp-invalid', 'api.render.html-alias', 'api.render.props', 'api.render.props-default', 'api.render.result', 'api.render.sync-mode-await', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component without asynchronous work gives what the model says (seed 15, without async mode)",
	kind: 'runtime',
	modes: ['server'],
	testServer: (ctx) => runSessions(ctx, [
		[{ csp: { nonce: 'n0' } }, [
			['body', "<b>-</b><p>-</p><span></span><em>2</em><span>false</span><span></span>"],
			['head', "<meta>"],
			['html', "<b>-</b><p>-</p><span></span><em>2</em><span>false</span><span></span>"],
			['await', {"head":"<meta>","body":"<b>-</b><p>-</p><span></span><em>2</em><span>false</span><span></span>","html":"<b>-</b><p>-</p><span></span><em>2</em><span>false</span><span></span>","script":null,"hashes":[]}]
		]],
		[{ props: { p: null, x: undefined } }, [
			['html', "<b>-</b><p>-</p><span></span><em>2</em><span>true</span><span></span>"],
			['body', "<b>-</b><p>-</p><span></span><em>2</em><span>true</span><span></span>"],
			['head', "<meta>"],
			['await', {"head":"<meta>","body":"<b>-</b><p>-</p><span></span><em>2</em><span>true</span><span></span>","html":"<b>-</b><p>-</p><span></span><em>2</em><span>true</span><span></span>","script":null,"hashes":[]}]
		]],
		[{ props: { x: '<&' }, idPrefix: 'a', csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}],
		[{ props: { p: true, q: '', x: null }, csp: { nonce: '', hash: true } }, [
			['await', {"head":"<meta>","body":"<b>-</b><p>-</p><span title=\"\">true</span><span>false</span><span></span>","html":"<b>-</b><p>-</p><span title=\"\">true</span><span>false</span><span></span>","script":null,"hashes":[]}],
			['head', "<meta>"],
			['body', "<b>-</b><p>-</p><span title=\"\">true</span><span>false</span><span></span>"],
			['head', "<meta>"]
		]],
		[undefined, [
			['await', {"head":"<meta>","body":"<b>-</b><p>-</p><span></span><em>2</em><span>false</span><span></span>","html":"<b>-</b><p>-</p><span></span><em>2</em><span>false</span><span></span>","script":null,"hashes":[]}],
			['body', "<b>-</b><p>-</p><span></span><em>2</em><span>false</span><span></span>"],
			['body', "<b>-</b><p>-</p><span></span><em>2</em><span>false</span><span></span>"],
			['html', "<b>-</b><p>-</p><span></span><em>2</em><span>false</span><span></span>"]
		]],
		[{ props: { p: 's', q: null, x: 3 }, idPrefix: '', csp: { hash: true } }, [
			['head', "<meta name=\"3\">"],
			['head', "<meta name=\"3\">"],
			['body', "<b>-</b><p>-3</p><span>s</span><span>false</span><span title=\"3\"></span>"],
			['await', {"head":"<meta name=\"3\">","body":"<b>-</b><p>-3</p><span>s</span><span>false</span><span title=\"3\"></span>","html":"<b>-</b><p>-3</p><span>s</span><span>false</span><span title=\"3\"></span>","script":null,"hashes":[]}]
		]]
	])
});
