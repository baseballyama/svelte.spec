<script>
	import C2 from './C2.svelte';
	let { value = $bindable(), reg } = $props();
	reg(1, (v) => (value = v));
</script>

<output>{JSON.stringify(value)}</output>
<C2 bind:value {reg} />
