<script lang="ts">
	let v = 'a', w = 'b';
	let el, f = (x) => x;
	let o = { a: 'a', b: { c: 'c' } };
	const k = { a: 'a' };
</script>

<input bind:value={(v as any)} />
<input bind:value={((v)!)} />
<input bind:value={(<any>v)} />
<input bind:value={((v as any) as string)} />
<input bind:value={(o as any).a} />
<input bind:value={(o!.b!).c} />
<input bind:value={(o satisfies any).a} />
