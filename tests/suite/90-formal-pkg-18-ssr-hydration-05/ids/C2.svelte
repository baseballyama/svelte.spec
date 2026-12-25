<script>
	import { script } from './run.js';
	import C3 from './C3.svelte';
	const uid = $props.id();
	script('a1', uid);
</script>

<i id={uid}>{uid}</i><C3 />
