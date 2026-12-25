import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.html-deprecated', 'api.render.id-prefix-invalid', 'api.render.props', 'api.render.props-default', 'api.render.thenable', 'async.ssr.sync-invalid'],
	description: "Reading and awaiting render results of a random component with await expressions gives what the model says (seed 6, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ idPrefix: '' }, [
			['head', {"error":"await_invalid"}],
			['body', {"error":"await_invalid"}],
			['head', {"error":"await_invalid"}]
		]],
		[{}, [
			['await', {"head":"<meta>","body":"<p>false-</p><span>false</span><span title=\"true\"></span><em>2</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta>","body":"<p>false-</p><span>false</span><span title=\"true\"></span><em>2</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { q: 3, x: true }, idPrefix: 'a--b' }, [
			['body', {"error":"invalid_id_prefix"}],
			['head', {"error":"invalid_id_prefix"}],
			['head', {"error":"invalid_id_prefix"}]
		]],
		[undefined, [
			['await', {"head":"<meta>","body":"<p>false-</p><span>false</span><span title=\"true\"></span><em>2</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta>","body":"<p>false-</p><span>false</span><span title=\"true\"></span><em>2</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: 0, q: 0 }, idPrefix: 'a-b' }, [
			['await', {"head":"<meta>","body":"<p>false-</p><span>false</span><span title=\"0\"></span><em>2</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta>","body":"<p>false-</p><span>false</span><span title=\"0\"></span><em>2</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { q: 0 }, idPrefix: 'a-b', csp: {} }, [
			['await', {"head":"<meta>","body":"<p>false-</p><span>false</span><span title=\"0\"></span><em>2</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta>","body":"<p>false-</p><span>false</span><span title=\"0\"></span><em>2</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]]
	])
});
