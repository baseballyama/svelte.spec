<script lang="ts">
	import { x } from './x.js';
	function f() {
		(<any>x) = 2;
	}
</script>
