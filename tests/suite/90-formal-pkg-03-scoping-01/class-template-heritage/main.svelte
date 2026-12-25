<script>
	import { C as C } from './dep.js';
</script>

<i>{(class C extends Object.assign(class {}, { read: () => C.kind }) { static kind = 'inner'; }).read()}</i><i>{C.kind}</i>
