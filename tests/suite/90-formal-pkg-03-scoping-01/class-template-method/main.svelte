<script>
	import { C as C } from './dep.js';
</script>

<i>{(class C { static kind = 'inner'; static read() { return C.kind; } }).read()}</i><i>{C.kind}</i>
