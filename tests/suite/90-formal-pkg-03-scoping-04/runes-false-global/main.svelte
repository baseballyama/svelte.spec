<script>
	import './globals.js';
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
<p>{$scopingLower}</p>
<p>{$ScopingUpper}</p>
