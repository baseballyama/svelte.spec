<script>
	import Show from './Show.svelte';
	let color = $state('red');
</script>

<Show a="1" --color={color} />
