<script>
	import { script, ran, act, att } from './run.js';
	import { v } from './values.svelte.js';
	const uid = $props.id();
	script('c14', uid);
	$effect(() => ran('effect', 'e15'));
</script>

<button disabled={v.g} title={v.z} {@attach att('u16')}>{v.a}</button><button disabled={v.f} title={v.z} use:act={'u18'} use:act={'u19'}>t17-{v.a}</button><img alt="" src={v.same} />
