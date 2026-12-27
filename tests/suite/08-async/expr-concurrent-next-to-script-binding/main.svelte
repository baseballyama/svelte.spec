<script>
	import { load_other, load_script, settle } from './requests.js';

	export { settle };

	const x = await load_script();
</script>

<b>{x}</b>
<b>{await load_other()}</b>
