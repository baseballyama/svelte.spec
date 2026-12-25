<script>
	import { script } from './run.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	const uid = $props.id();
	script('a', uid);
</script>

<i id={uid}>{uid}</i><C2 /><C4 />
