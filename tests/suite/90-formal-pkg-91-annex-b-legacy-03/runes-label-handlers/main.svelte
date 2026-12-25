<script>
	let x = 0;
</script>

<button onclick={() => {
	$: x = 1;
}}>a</button>
<p onclick={function () {
	$: x = 2;
}}>{x}</p>
