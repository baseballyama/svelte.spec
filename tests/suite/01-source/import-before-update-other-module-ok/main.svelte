<script>
	import { beforeUpdate } from './lifecycle.js';
	let r = $state(0);
	beforeUpdate();
</script>

<p>{r}</p>
