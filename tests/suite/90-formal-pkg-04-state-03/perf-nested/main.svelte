<script module>
	function m() {
		class A {}
	}
	const n = () => {
		if (m) {
			class B {}
		}
	};
</script>

<script>
	function f() {
		class C {}
	}
	const g = () => {
		class D {
			m() {
				class E {}
			}
		}
	};
	class S {
		static {
			class F {}
		}
	}
</script>

<button onclick={() => { class G {} }}>x</button>
