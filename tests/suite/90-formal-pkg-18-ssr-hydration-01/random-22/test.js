import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.html-alias', 'api.render.props', 'api.render.props-default', 'api.render.result', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component without asynchronous work gives what the model says (seed 22, without async mode)",
	kind: 'runtime',
	modes: ['server'],
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { p: '', q: '' }, idPrefix: 'a', csp: { nonce: 'n0' } }, [
			['await', {"head":"<meta>","body":"<b>false-</b><b>false-1</b><b>false-2</b><b>false-3</b><em>2</em><span></span><i>1</i>","html":"<b>false-</b><b>false-1</b><b>false-2</b><b>false-3</b><em>2</em><span></span><i>1</i>","script":null,"hashes":[]}],
			['await', {"head":"<meta>","body":"<b>false-</b><b>false-1</b><b>false-2</b><b>false-3</b><em>2</em><span></span><i>1</i>","html":"<b>false-</b><b>false-1</b><b>false-2</b><b>false-3</b><em>2</em><span></span><i>1</i>","script":null,"hashes":[]}]
		]],
		[undefined, [
			['await', {"head":"<meta>","body":"<b>false-</b><b>false-1</b><b>false-2</b><b>false-3</b><em>2</em><span></span><i>1</i>","html":"<b>false-</b><b>false-1</b><b>false-2</b><b>false-3</b><em>2</em><span></span><i>1</i>","script":null,"hashes":[]}],
			['await', {"head":"<meta>","body":"<b>false-</b><b>false-1</b><b>false-2</b><b>false-3</b><em>2</em><span></span><i>1</i>","html":"<b>false-</b><b>false-1</b><b>false-2</b><b>false-3</b><em>2</em><span></span><i>1</i>","script":null,"hashes":[]}]
		]],
		[{ props: { x: 3 }, csp: { nonce: 'n0' } }, [
			['html', "<b>false-</b><b>false-1</b><b>false-2</b><b>false-3</b><em>2</em><span title=\"3\">3</span><i>1</i>"],
			['body', "<b>false-</b><b>false-1</b><b>false-2</b><b>false-3</b><em>2</em><span title=\"3\">3</span><i>1</i>"],
			['body', "<b>false-</b><b>false-1</b><b>false-2</b><b>false-3</b><em>2</em><span title=\"3\">3</span><i>1</i>"]
		]],
		[undefined, [
			['await', {"head":"<meta>","body":"<b>false-</b><b>false-1</b><b>false-2</b><b>false-3</b><em>2</em><span></span><i>1</i>","html":"<b>false-</b><b>false-1</b><b>false-2</b><b>false-3</b><em>2</em><span></span><i>1</i>","script":null,"hashes":[]}],
			['await', {"head":"<meta>","body":"<b>false-</b><b>false-1</b><b>false-2</b><b>false-3</b><em>2</em><span></span><i>1</i>","html":"<b>false-</b><b>false-1</b><b>false-2</b><b>false-3</b><em>2</em><span></span><i>1</i>","script":null,"hashes":[]}]
		]],
		[{ props: { p: 0, x: 's' } }, [
			['head', "<meta name=\"s\">"],
			['head', "<meta name=\"s\">"],
			['head', "<meta name=\"s\">"]
		]],
		[{ idPrefix: 'a' }, [
			['body', "<b>false-</b><b>false-1</b><b>false-2</b><b>false-3</b><em>2</em><span></span><i>1</i>"],
			['head', "<meta>"],
			['body', "<b>false-</b><b>false-1</b><b>false-2</b><b>false-3</b><em>2</em><span></span><i>1</i>"]
		]]
	])
});
