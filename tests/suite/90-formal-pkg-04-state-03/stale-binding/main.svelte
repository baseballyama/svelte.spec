<script>
	import Child from './Child.svelte';
	const id = (x) => x;
	const o = $state({});
</script>

<Child bind:x={() => 1, (v) => (o.a = v)} />
<Child bind:x={() => 1, (v) => id((o.b = v))} />
<Child bind:x={() => 1, (v) => { return (o.c = v); }} />
<Child bind:x={() => 1, function (v) { return (o.d = v); }} />
<Child bind:x={() => 1, (v) => id(() => (o.e = v))()} />
