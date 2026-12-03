<script>
	import { register } from './register.js';
	// the call goes through a local alias of the imported function
	const reg = register;
	reg('child');
</script>

<p>child</p>
