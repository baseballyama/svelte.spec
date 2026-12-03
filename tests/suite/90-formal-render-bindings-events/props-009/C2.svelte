<script>
	import C3 from './C3.svelte';
	let { value = $bindable(), reg } = $props();
	reg(2, (v) => (value = v));
</script>

<output>{JSON.stringify(value)}</output>
<C3 bind:value {reg} />
