<script>
	let selected = { label: 'a' };
	let attribute = { n: 0 };
	let content = { n: 0 };
	let count = 0;
	const bump = (o) => (o.n += 1);
	const log = (x) => console.log('count ' + x);

	function go() {
		bump(attribute);
		bump(content);
		selected.label += '!';
	}
	function touch() {
		attribute = attribute;
		content = content;
		count = count;
	}
</script>

<select bind:value={selected} title={attribute.n}>
	<option value={selected}>{content.n} {count}</option>
</select>
<button on:click={go}>go</button>
<button on:click={touch}>touch</button>
{log(count)}
