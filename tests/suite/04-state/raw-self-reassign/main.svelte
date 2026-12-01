<script>
	let list = $state.raw([1]);
</script>

<button
	onclick={() => {
		list.push(2);
		list = list;
	}}>self</button
>
<button onclick={() => (list = [...list])}>copy</button>
<p>{list.join(',')}</p>
