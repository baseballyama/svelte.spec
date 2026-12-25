<script>
	import { getter, set } from './helpers.js';

	let v = $state('x');
	const f0 = getter(0, ['y']);
</script>

<input type="file" bind:value={v} />
<input id="b" type="file" bind:value={f0, set} name="n" />
<input type="text" bind:value={v} />
