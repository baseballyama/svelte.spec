<svelte:options runes={true} />

<script>
	import Mid from './Mid.svelte';
	import Counter from './Counter.svelte';
	let a = $state('main');
</script>

<Mid><b slot="x">{a}</b><Counter label={a} /></Mid><Mid /><button onclick={() => { a = 'changed' }}>x</button>
