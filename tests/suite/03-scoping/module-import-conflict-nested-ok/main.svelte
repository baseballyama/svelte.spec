<script module>
	import { FOO } from './x.js';
	function ok() {
		let FOO;
		return FOO;
	}
</script>

<script>
	function ok2() {
		let FOO = 'local';
		return FOO;
	}
</script>

<p>{FOO} {ok2()}</p>
