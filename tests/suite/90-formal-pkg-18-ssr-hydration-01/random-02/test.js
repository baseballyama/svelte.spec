import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.html-alias', 'api.render.id-prefix-invalid', 'api.render.props', 'api.render.props-default', 'api.render.result', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component without asynchronous work gives what the model says (seed 2, without async mode)",
	kind: 'runtime',
	modes: ['server'],
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { p: '', q: 0, x: 's' }, idPrefix: '' }, [
			['body', "<p>-</p><b>0-s</b><i>1</i>"],
			['html', "<p>-</p><b>0-s</b><i>1</i>"],
			['head', "<meta>"]
		]],
		[{ props: { p: 3, q: undefined, x: null }, csp: { hash: true } }, [
			['head', "<meta>"],
			['head', "<meta>"],
			['head', "<meta>"]
		]],
		[{ idPrefix: '' }, [
			['await', {"head":"<meta>","body":"<p>-</p><b>3-</b><i>1</i>","html":"<p>-</p><b>3-</b><i>1</i>","script":null,"hashes":[]}],
			['await', {"head":"<meta>","body":"<p>-</p><b>3-</b><i>1</i>","html":"<p>-</p><b>3-</b><i>1</i>","script":null,"hashes":[]}]
		]],
		[{ props: { p: undefined }, idPrefix: 'a' }, [
			['html', "<p>-</p><b>3-</b><i>1</i>"],
			['head', "<meta>"],
			['head', "<meta>"]
		]],
		[{ idPrefix: 'a' }, [
			['html', "<p>-</p><b>3-</b><i>1</i>"],
			['body', "<p>-</p><b>3-</b><i>1</i>"],
			['html', "<p>-</p><b>3-</b><i>1</i>"]
		]],
		[{ props: {}, idPrefix: 'a--b' }, [
			['await', {"error":"invalid_id_prefix"}],
			['await', {"error":"invalid_id_prefix"}]
		]]
	])
});
