<script module>
	import { x } from './x.js';
	function from_module() {
		return x;
	}
</script>

<script>
	class x {
		static label = 'class';
	}
</script>

<p>{typeof x} {x.label} {from_module()}</p>
