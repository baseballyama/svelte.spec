<script>
	import Input from './Input.svelte';
	let form = $state({ fields: [{ n: 1 }] });
</script>

<Input bind:value={form.fields[0].n} />
<p>{form.fields[0].n}</p>
