<script>
	export let onclick;
	export let onping = () => console.log('default');
</script>

<button {onclick}>child</button>
<p onping={onping}></p>
