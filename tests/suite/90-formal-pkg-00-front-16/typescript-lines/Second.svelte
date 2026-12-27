<script
	lang="ts"
	>
	let n: number = 1;
	let t: string = 't';
</script
	>
{#snippet
	s
	(v)
	}<b>{v}</b>{
	/snippet
	}<p
	title
	=
	{t}
	>{@render
	s(n)
	}</p
	>
