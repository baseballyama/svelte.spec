<script>
	import { C as C } from './dep.js';
</script>

<i>{(class C { static kind = 'inner'; static value = (() => ((f) => f())(() => C.kind))(); }).value}</i><i>{C.kind}</i>
