<script>
	const yes = Date.now() > 0;
	const word = Date.now() > 0 ? 'w' : '';
	const attrs = { id: 'z', class: 'z', title: 'z' };
</script>

<p class={['a', word]}>x</p>
<q class={{ a: yes, [word]: yes }}>x</q>
<b class={{ a: yes, ...attrs }}>x</b>
<i class={[[(word && word)]]}>x</i>
<u class={[]}>x</u>
<s title={{ a: yes }}>x</s>

<style>
	p.z { color: red; }
	q.z { color: red; }
	b.z { color: red; }
	i.z { color: red; }
	s[title="z"] { color: red; }
</style>
