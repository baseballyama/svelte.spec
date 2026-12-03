<script module>
	import { x } from './x.js';
	function from_module() {
		return x;
	}
</script>

<script>
	function x() {
		return 'function';
	}
</script>

<p>{x()} {from_module()}</p>
