export const mixin = (C) =>
	class extends C {
		hello() {
			return 'hi';
		}
	};
