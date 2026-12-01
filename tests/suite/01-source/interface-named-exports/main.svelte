<script>
	import * as child from './Child.svelte';
	import * as plain from './Plain.svelte';

	const before = child.count;
	child.increment();
	const after = child.count;
</script>

<p>{Object.keys(child).sort().join(',')}</p>
<p>{Object.keys(plain).sort().join(',')}</p>
<p>{child.answer} {child.fromHelper} {after - before}</p>
<child.default />
