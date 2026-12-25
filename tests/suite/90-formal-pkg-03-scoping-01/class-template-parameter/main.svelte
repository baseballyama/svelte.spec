<script>
	import { C as C } from './dep.js';
</script>

<i>{(class C { static kind = 'inner'; static read(C) { return C.kind; } }).read({ kind: 'parameter' })}</i><i>{C.kind}</i>
