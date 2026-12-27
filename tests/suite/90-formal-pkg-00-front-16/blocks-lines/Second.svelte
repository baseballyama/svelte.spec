<script>
	let n = $state(0);
	let xs = ['a', 'b'];
	const up = () => n++;
</script>
<button onclick={up}>+</button>{#snippet
	s
	(v)
	}<u>{v}</u>{
	/snippet
	}{#if
	n > 0
	}<b>{n}</b>{:else
	if
	n < 0
	}neg{
	:else
	}<i>zero</i>{
	/if
	}{#each
	xs as
	x
	,
	i
	(
	x
	)
	}{@const
	y
	=
	x + i
	}<s>{y}</s>{
	:else
	}none{
	/each
	}{#each
	[] as
	x
	}{x}{
	:else
	}<s>none</s>{
	/each
	}{#key
	n
	}<em>k</em>{
	/key
	}{@html
	'h'
	}{@render
	s(n)
	}
