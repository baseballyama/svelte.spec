<script>
	import { b } from './dep.js';
</script>

<div>
	{const b = 'inner'}
	<i>{b}</i><p>{b}</p>
</div>
<i>{b}</i>
