<script>
	let items = $state(['a', 'b']);
</script>

<ul
	class="list"
>
	{#each
		items
		as
		item,
		i
	}
		<li
			data-i={i}
		>{item}</li
		>
	{
		/each
	}
</ul>
