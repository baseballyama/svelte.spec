<script>
	import { C as C } from './dep.js';
</script>

<i>{(class C { static kind = 'inner'; static read = (v = () => C.kind) => v(); }).read()}</i><i>{C.kind}</i>
