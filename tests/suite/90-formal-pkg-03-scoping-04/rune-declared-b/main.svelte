<script>
	import { call } from './stores.js';
	function state() {}
	state.subscribe = call('state').subscribe;
	class derived {
		static subscribe = call('derived').subscribe;
	}
	import { named as effect } from './exports.js';
	import props from './exports.js';
	const bindable = call('bindable');
	let inspect = call('inspect');
	var host = call('host');
	const all = [$state('y'), $derived('y'), $effect('y'), $props('y'), $bindable('y'), $inspect('y'), $host('y')].join();
</script>

<p>{all}</p>
<p>{$state('x')}</p>
<p>{$derived('x')}</p>
<p>{$effect('x')}</p>
<p>{$props('x')}</p>
<p>{$bindable('x')}</p>
<p>{$inspect('x')}</p>
<p>{$host('x')}</p>
