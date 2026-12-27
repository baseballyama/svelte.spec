<script>
	import Old from './Old.svelte';
	import New from './New.svelte';
	let a = $state('a');
</script>

<Old let:v>{a}{v}</Old><New let:v={w}>{a}{w}</New><button onclick={() => { a = 'A' }}>x</button>
