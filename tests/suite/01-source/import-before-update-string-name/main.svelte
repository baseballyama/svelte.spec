<script>
	import { "beforeUpdate" as bu } from 'svelte';
	let x = $state(0);
	bu(() => {});
</script>

<p>{x}</p>
