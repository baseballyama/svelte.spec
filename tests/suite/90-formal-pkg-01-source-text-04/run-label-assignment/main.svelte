<script>
	import { out, get0, set0, get1, set1 } from './labels.svelte.js';

	out.push(get0());
	out.push(get1());
	export const written = () => out;
	export const sets = [set0, set1];
</script>

<p>{out.join(' ')}</p>
<p>{get0()} {get1()}</p>
