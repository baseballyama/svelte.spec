<script>
	import { script, ran, act, att } from './run.js';
	import { v } from './values.svelte.js';
	const uid = $props.id();
	script('c13', uid);
	$effect(() => ran('effect', 'e14'));
	$effect(() => ran('effect', 'e15'));
</script>

<div {...v.o} {@attach att('u18')} {@attach att('u19')}><input value={v.a} title={v.z} /><img alt="" src={v.same} /><span title={v.z} {...v.o} {@attach att('u17')}>t16-{v.n}</span></div><p {...v.o} use:act={'u21'}>t20-{v.a}</p>
