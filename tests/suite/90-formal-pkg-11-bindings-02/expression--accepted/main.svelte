<script>
	import Child from './Child.svelte';
	let v = 'a', w = 'b';
	let el, f = (x) => x;
	let o = { a: 'a', b: { c: 'c' } };
	const k = { a: 'a' };
</script>

<input bind:value={v} />
<input bind:value={((v))} />
<input bind:value={/* c */ (v)} />
<input bind:value={o.a} />
<input bind:value={(o).a} />
<input bind:value={(o.a)} />
<input bind:value={((o.b)).c} />
<input bind:value={o['a']} />
<input bind:value={o[v]} />
<input bind:value={o[f(v)]} />
<input bind:value={o[v?.length]} />
<input bind:value={o[v, w]} />
<Child bind:x={(o.b).c} bind:v />
<p bind:this={(o).b[f(1)]}></p>
