<script>
	import Child from './Child.svelte';
	const o = $state({});
	o.s = {};
	if (o) o.t = {};
	o.group = [];
</script>

<button onclick={() => { o.a = {}; }}>x</button>
<button onclick={() => (o.b = {})}>x</button>
<button onclick={() => (o.c ??= [])}>x</button>
<button onclick={(e) => (o.d ||= {})}>x</button>
<button onclick={function () { o.e = {}; }}>x</button>
<svelte:element this={"button"} onclick={() => (o.k = {})}>x</svelte:element>
<p bind:this={o.p}></p>
<Child bind:x={o.x} />
<Child bind:x={() => o.y, (v) => (o.y = v)} />
<Child bind:x={() => o.z, (v) => { o.z = v; }} />
<input type="checkbox" value="1" bind:group={o.group} />
