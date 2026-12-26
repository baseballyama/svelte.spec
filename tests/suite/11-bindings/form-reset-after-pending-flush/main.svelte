<script>
	let selected = $state('a');
	let text = $state('t');

	export const get = () => [selected, text];
	export function assign_and_reset(form) {
		selected = 'b';
		text = 'u';
		form.reset();
	}
</script>

<form>
	<select bind:value={selected}><option value={selected}>o</option></select>
	<input bind:value={text} defaultValue={text + '!'} />
</form>
