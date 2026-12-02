<script>
	let simple = $state(false);
	let simple_copy = $state(false);
	let rest_checked = $state(false);
	let rest_copy = $state(false);
	let rest = $state(() => ({}));
	let text = $state('');
</script>

<input class="simple" type="checkbox" onchange={() => (simple_copy = simple)} bind:checked={simple} />
<input class="rest" type="checkbox" onchange={() => (rest_copy = rest_checked)} {...rest()} bind:checked={rest_checked} />
<input class="text" bind:value={text} {...rest()} oninput={() => console.log('oninput', text)} />
<output>{simple} {simple_copy} {rest_checked} {rest_copy}</output>
